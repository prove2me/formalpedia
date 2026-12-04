-- Prove2me | Theorems.hex_b9.hex_e8.Thm_P2M_GlobalTheory_CompanionTheory_FirstChernComparison_lam_r__4dbdb8840aec
-- name    : P2M_GlobalTheory_CompanionTheory_FirstChernComparison_lam_r__4dbdb8840aec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:26:06.176532+00:00
-- url     : https://prove2.me/theorems/b9e8ac4c-ca3a-588b-954f-7a511757eda0
-- title:
--   P2 M Global Theory Companion Theory First Chern Comparison lam r  4dbdb8840aec: P2 M Global Theory Companion Theory First Chern Comparison lam r  4dbdb8840aec
-- statement:
--   The P2 M Global Theory Companion Theory First Chern Comparison lam r  4dbdb8840aec construction uses the P2 M Global Theory Companion Theory First Chern Comparison lam r  4dbdb8840aec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L198-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L198-L202

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X}
variable (k : Bool) (n : ℕ)

theorem P2M_GlobalTheory_CompanionTheory_FirstChernComparison_lam_r__4dbdb8840aec (Λ : E.Lift G D) {c₀ c₁ c₂ : C} (a : c₀ ⟶ c₁) (b : c₁ ⟶ c₂) (c : c₀ ⟶ c₂) :
    Units.map ((gG k n G).map b).φ.toMonoidHom ((lam k n Λ).w a) * (lam k n Λ).w b * ((lam k n Λ).w c)⁻¹ =
      Units.map (tm (G.obj c₂).1.obj n) (Units.map (PAlg.Hom.f (G.map b).1.hom).toMonoidHom (Λ.w a) * Λ.w b * (Λ.w c)⁻¹) := by sorry

alias «GlobalTheory».«CompanionTheory».«FirstChernComparison».«lam_r'» := P2M_GlobalTheory_CompanionTheory_FirstChernComparison_lam_r__4dbdb8840aec
