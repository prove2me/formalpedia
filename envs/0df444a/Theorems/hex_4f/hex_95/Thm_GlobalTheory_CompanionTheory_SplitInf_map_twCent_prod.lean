-- Prove2me | Theorems.hex_4f.hex_95.Thm_GlobalTheory_CompanionTheory_SplitInf_map_twCent_prod
-- name    : GlobalTheory.CompanionTheory.SplitInf.map_twCent_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:26.653276+00:00
-- url     : https://prove2.me/theorems/4f955402-6a4d-5a2d-bcec-d150739d4af0
-- title:
--   Split Inf: map tw Cent prod
-- statement:
--   The Split Inf construction uses the map tw Cent prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousCornerGL.lean#L16-L33

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_d3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCornerGL
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitInf
variable {G H : Type} [Group G] [Group H]

theorem GlobalTheory.CompanionTheory.SplitInf.map_twCent_prod {A B : Type} [Group A] [Group B] (e : G ≃* A × B) (θ : Monoid.End G) (θ₁ : Monoid.End A)
    (θ₂ : Monoid.End B) (h : ∀ g, e (θ g) = (θ₁ (e g).1, θ₂ (e g).2)) (δ : G) :
    (twCent θ δ).map e.toMonoidHom = (twCent θ₁ (e δ).1).prod (twCent θ₂ (e δ).2) := by sorry
