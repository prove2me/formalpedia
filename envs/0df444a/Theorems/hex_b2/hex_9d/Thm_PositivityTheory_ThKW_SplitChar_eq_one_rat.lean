-- Prove2me | Theorems.hex_b2.hex_9d.Thm_PositivityTheory_ThKW_SplitChar_eq_one_rat
-- name    : PositivityTheory.ThKW.SplitChar.eq_one_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:06:32.116676+00:00
-- url     : https://prove2.me/theorems/b29d4201-bc04-5c3e-8c90-7cd4b9299a31
-- title:
--   Split Char: eq one rat
-- statement:
--   The Split Char construction uses the eq one rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/UnitaryCharEqOneOfTrivialRationalSplitPlace.lean#L192-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/UnitaryCharEqOneOfTrivialRationalSplitPlace.lean#L192-L212

import Mathlib
import Definitions.hex_71.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ExistsSplitAt
import Definitions.hex_8d.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsAlt
import Definitions.hex_22.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_DoubledTargetWeilTransportRestrictFirstFactorImp
import Definitions.hex_e3.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitaryCharEqOneOfTrivialRationalSplitPlace
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_SplitCharTrivial_cut_rf
import Theorems.hex_0d.hex_0c.Thm_GlobalTheory_SplitCharTrivial_cut_val
import Theorems.hex_ed.hex_b5.Thm_GlobalTheory_SplitCharTrivial_eq_one_rat
import Theorems.hex_8f.hex_df.Thm_GlobalTheory_SplitCharTrivial_exists_seq
import Theorems.hex_aa.hex_1b.Thm_GlobalTheory_SplitCharTrivial_map_cut
import Theorems.hex_b7.hex_de.Thm_GlobalTheory_SplitCharTrivial_map_sub_one
import Theorems.hex_35.hex_54.Thm_GlobalTheory_SplitCharTrivial_tendsto_UJ
import Theorems.hex_6c.hex_4a.Thm_GlobalTheory_SplitCharTrivial_tendsto_rf
import Theorems.hex_b9.hex_cc.Thm_GlobalTheory_SplitDetChar_cut_val
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.SplitChar
open Filter Topology
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open GlobalTheory.UnRep GlobalTheory.SplitIdem
open GlobalTheory.SplitCharTrivial (cut cutH cut_val cT_add cT_smul rf tendsto_UJ tendsto_rf norm_cut cut_rf exists_seq map_sub_one map_cut)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ} {c : E ≃ₐ[F] E} {J : Matrix (Fin n) (Fin n) E}
local notation "σ" => (c : E →ₐ[F] E)
variable {ν : GAF (c : E →ₐ[F] E) J →* Circle}

theorem PositivityTheory.ThKW.SplitChar.eq_one_rat (hcm : IsCMExt F E σ) (hH : IsHermForm c Jᵀ) (hν : Continuous ν) (hq : ∀ γ ∈ GQF σ J, ν γ = 1)
    (hs : ∀ e, IsSplitIdemF σ e → ∀ g, SuppAtF σ e J g → ν g = 1) (l : List ((Fin n → E) × E))
    (hl : ∀ p ∈ l, hermE c Jᵀ p.1 p.1 ≠ 0 ∧ p.2 * c p.2 = 1) :
    ∀ γ : GAF σ J, mtF σ J γ = (l.map fun p => GlobalTheory.UnRep.refl c Jᵀ p.1 p.2).prod.map (incAF F E) →
      ν (pInf σ J γ) = 1 := by sorry
