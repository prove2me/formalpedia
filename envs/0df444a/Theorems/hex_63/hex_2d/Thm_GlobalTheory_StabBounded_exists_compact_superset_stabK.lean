-- Prove2me | Theorems.hex_63.hex_2d.Thm_GlobalTheory_StabBounded_exists_compact_superset_stabK
-- name    : GlobalTheory.StabBounded.exists_compact_superset_stabK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:11:02.49239+00:00
-- url     : https://prove2.me/theorems/632d18f4-a747-5819-abb2-a61164aad920
-- title:
--   Stab Bounded: exists compact superset stab K
-- statement:
--   The Stab Bounded construction uses the exists compact superset stab K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativelyCompactStabilizer.lean#L27-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativelyCompactStabilizer.lean#L27-L67

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_7a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCommutingIsometriesBoundedStatement
import Definitions.hex_1d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupBoundedEntriesCompactStatement
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimageStatement
import Definitions.hex_2b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionStableBaseChangeStatement
import Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.WeilM GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.StabBounded

theorem GlobalTheory.StabBounded.exists_compact_superset_stabK : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (X : Spc F E n) (r s : ℕ), B.IsGood σ → X.IsHerm σ B r s → ∃ C : Set (UA σ X.J), IsCompact C ∧ ((GlobalTheory.StabHaar.stabK B X : Subgroup (UA σ X.J)) : Set (UA σ X.J)) ⊆ C := by sorry
