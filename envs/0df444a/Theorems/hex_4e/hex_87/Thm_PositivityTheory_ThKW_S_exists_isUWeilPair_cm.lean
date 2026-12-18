-- Prove2me | Theorems.hex_4e.hex_87.Thm_PositivityTheory_ThKW_S_exists_isUWeilPair_cm
-- name    : PositivityTheory.ThKW.S.exists_isUWeilPair_cm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:16:50.289843+00:00
-- url     : https://prove2.me/theorems/4e876b22-7ff4-5712-9eec-89ed758239f2
-- title:
--   S: exists is UWeil Pair cm
-- statement:
--   The S construction uses the exists is UWeil Pair cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilPairExistence/ExistsIsUWeilPairCm.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilPairExistence/ExistsIsUWeilPairCm.lean#L17-L39

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_d7.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ExistsWeilTransportAdelicSchwartzCmExtensionImpo
import Definitions.hex_32.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_TransportedWeilDatumCMPreservesSchwartzHeisenber
import Definitions.hex_53.hex_c0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_WeilDatumTransportCmPreservesAdmissibleFormsImpo
import Definitions.hex_70.hex_bd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_IsUnitaryOnWeilDatumTransportAdelicSchwartz2
import Definitions.hex_cb.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ContinuousTransportWeilDatumCmExtensionImports
import Definitions.hex_8f.hex_35.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_TargetDoubling
import Definitions.hex_b2.hex_61.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsDblTarget
import Definitions.hex_21.hex_a4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsIsUWeilPairCm
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels

theorem PositivityTheory.ThKW.S.exists_isUWeilPair_cm : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ → PositivityTheory.ThKW.LatH σ JS JT ξ₀ →
      ∀ (χS χT : (AF F ⊗[F] E)ˣ →* Circle), Formalism.IndefR.DatumF.IsHeckeCharF χS → Formalism.IndefR.DatumF.IsHeckeCharF χT →
        Formalism.IndefR.DatumF.ResEtaF χS nS → Formalism.IndefR.DatumF.ResEtaF χT nT →
        ∀ ω, Formalism.IndefR.DatumF.IsWeilDatumOF σ JS JT (fun w : InfinitePlace F => (B.emb w).1) ξ₀ B.ψ χS χT ω →
        ∀ (JA : Matrix (Fin nT) (Fin nT) E) (JB : Matrix (Fin nS) (Fin nS) E) (ξ : AF F ⊗[F] E), JA = JTᵀ →
          ξ • incM F JB = incM F (ξ₀ • JS⁻¹) →
          ∀ (κ : Type) [Fintype κ] (co : Darboux (symp (cA σ) ξ (incM F JA) (incM F JB)) κ),
            (∀ x : Matrix (Fin nT) (Fin nS) E, ∃ y z : κ → F,
              co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
            ∃ om, IsUWeilPair (cA σ) (adeleClass F) B.ψ ξ (incM F JA) (incM F JB) co χT χS om := by sorry
