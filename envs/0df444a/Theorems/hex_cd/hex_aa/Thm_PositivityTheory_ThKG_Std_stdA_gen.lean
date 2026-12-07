-- Prove2me | Theorems.hex_cd.hex_aa.Thm_PositivityTheory_ThKG_Std_stdA_gen
-- name    : PositivityTheory.ThKG.Std.stdA_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:15:50.159521+00:00
-- url     : https://prove2.me/theorems/cdaae971-eb5e-51c3-98f1-0718e6351c0f
-- title:
--   Std: std A gen
-- statement:
--   The Std construction uses the std A gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ExistsVol.lean#L219-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StandardValuations/ExistsVol.lean#L219-L283

import Definitions.hex_bf.hex_33.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ConeVal
import Definitions.hex_81.hex_2b.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_SmallFSing
import Definitions.hex_57.hex_60.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedDeterminedBySpherical
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Definitions.hex_26.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ResCardAndUniformizer
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_89.hex_a4.Def_Development_WeilBound_ThetaLifts_LocalTheory_StandardValuations_ExistsVol
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Std
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThKG.StdDict PositivityTheory.ThKG.Loc MeasureTheory ValuativeRel Topology GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E}
open PositivityTheory.ThK.SplitLoc
attribute [local instance] PositivityTheory.ThKG.Std.measFv
attribute [local instance] PositivityTheory.ThKG.Std.borelFv
attribute [local instance] PositivityTheory.ThKG.Std.scFv
variable {B : Base F E}

theorem PositivityTheory.ThKG.Std.stdA_gen {b a' : ℕ} {G : Geo σ (b + 2) a'} {G₁ : Geo σ b a'} {H : Plane E (b + 2) b} {H' : Plane E (b + 2 + a') (b + a')}
    (eV : G₁.V' = G.V') (hH : H.IsAdapted σ B G.V G₁.V 0 (b + 1)) (hH' : H'.IsAdapted σ B G.W G₁.W 0 (b + 1))
    {e ei ev e' ei' ev'} (he : IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e) (hl : IsEvLoc G.M G₁.M e ei ev)
    (he' : IsEv B G.M' G₁.M' 1 H'.ι (iso0 a' H') e') (hl' : IsEvLoc G.M' G₁.M' e' ei' ev') {K : Subgroup (UA σ G.V.J)} {μ : LocMeas K}
    (hK : IsStab B K) (hμ : μ.Is) {X om om' R Rf om₁ om₁' R₁ Rf₁} (T : IsMatched B G X om om' R Rf)
    (T₁ : IsMatched B G₁ X om₁ om₁' R₁ Rf₁) (w : B.P) (hw : w.1 ∈ X.T) :
    ∃ φ ∈ SB _, ∃ φ' ∈ SB _, Rf.p w φ = Rf.p' w φ' ∧ Rf₁.p' w (ev' w φ') ≠ 0 ∧
      Rf₁.p w (coneF B G.M om μ w (ev w) (shiftA H H') X.ν ((b + 2 - a') / 2) φ) =
        eps B.ψ (chrW X.ν (B.τ w)) (1 - (((b + 2 - a') / 2 : ℕ) : ℤ)) • Rf₁.p' w (ev' w φ') := by sorry
