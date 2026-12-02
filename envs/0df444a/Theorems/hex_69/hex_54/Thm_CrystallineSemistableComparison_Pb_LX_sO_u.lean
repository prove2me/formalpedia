-- Prove2me | Theorems.hex_69.hex_54.Thm_CrystallineSemistableComparison_Pb_LX_sO_u
-- name    : CrystallineSemistableComparison.Pb.LX.sO_u
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:07:16.328089+00:00
-- url     : https://prove2.me/theorems/69546256-81f2-51d8-a204-97b1cb762a39
-- title:
--   LX: s O u
-- statement:
--   The LX construction uses the s O u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/LocExactC.lean#L84-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/LocExactC.lean#L84-L89

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_46.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactA
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_00.hex_c7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactC
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_ConeZcls_exists_unit_lift
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_CompanionTheory_ConeZcls_pt_map
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_isUnit
import Theorems.hex_46.hex_63.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_mul
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.ConeZcls (ub ub_mul ub_nat ub_isUnit exists_unit_lift pt_map)
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LX
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {N : ℕ}
  (i : X ⟶ PSpace K N) {m e : ℕ} (y : Fin m → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) (s : ℕ)
variable {D : E.LineData X}

theorem CrystallineSemistableComparison.Pb.LX.sO_u (hD : IsTautologicalLineAt D N i) {V : Scheme.{0}} (j k : Fin (N + 1)) (a : V ⟶ pullback i (chart K N j))
    (b : V ⟶ pullback i (chart K N k)) (h : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _)
    (h' : (a ≫ sO i hD j) ≫ D.f = (b ≫ sO i hD k) ≫ D.f) :
    ((D.u (a ≫ sO i hD j) (b ≫ sO i hD k) h' : Γ(V, ⊤)ˣ) : Γ(V, ⊤)) =
      (a ≫ pullback.snd _ _).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of (ChartR K N j))).inv.hom (ratio K N j k)) := by sorry
