-- Prove2me | Theorems.hex_7a.hex_2e.Thm_PositivityTheory_ThKG_Loc_Cone_Vf_norm_eq_one
-- name    : PositivityTheory.ThKG.Loc.Cone.Vf.norm_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:27.953223+00:00
-- url     : https://prove2.me/theorems/7a2eaadd-e61a-551d-8834-f7a6a4bba057
-- title:
--   Vf: norm eq one
-- statement:
--   The Vf construction uses the norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PresOfHat.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ConeShifts/PresOfHat.lean#L58-L65

import Definitions.hex_5d.hex_cd.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_StarMemSchA
import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_14.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryDoubledBlockDiagOne
import Definitions.hex_88.hex_e4.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_PresOfHat
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f1.hex_2c.Thm_GlobalTheory_CompanionTheory_AdeleAnn_norm_eq_one
import Theorems.hex_1a.hex_3c.Thm_GlobalTheory_CompanionTheory_AdelicHeis_norm_eq_one
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_WeilM_IsUnitaryOn_norm_eq_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_aa.hex_de.Thm_UpperTheory_Reformulated_B_AdelicCharacterNormOne_norm_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct GlobalTheory.VacAny
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.LatVac
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locrep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.Cone.Vf.norm_eq_one {G : Type} [Group G] [TopologicalSpace G] {K : Subgroup G} (hK : IsCompact (K : Set G)) {f : G → ℂ}
    (hf : Continuous f) {k : G} (hk : k ∈ K) {c a : ℂ} (ha : a ≠ 0) (h : ∀ j : ℕ, f (k ^ j) = c ^ j * a) : ‖c‖ ≤ 1 := by sorry
