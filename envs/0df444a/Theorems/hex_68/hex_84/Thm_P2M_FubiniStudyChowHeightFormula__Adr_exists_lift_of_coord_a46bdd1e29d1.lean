-- Prove2me | Theorems.hex_68.hex_84.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_of_coord_a46bdd1e29d1
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_of_coord_a46bdd1e29d1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:04:35.493275+00:00
-- url     : https://prove2.me/theorems/6884274b-7fad-503d-a27e-2aefc71ac7da
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists lift of coord a46bdd1e29d1: P2 M Fubini Study Chow Height Formula  Adr exists lift of coord a46bdd1e29d1
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists lift of coord a46bdd1e29d1 construction uses the P2 M Fubini Study Chow Height Formula  Adr exists lift of coord a46bdd1e29d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L255-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L255-L290

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_of_coord_a46bdd1e29d1 (U : X.affineOpens) {d : ℕ} (t : MvPolynomial (Fin d) R →ₐ[R] Sec s U.1)
    (ht : t.toRingHom.FormallyEtale) (T : Thick (dp0 R) s) (f : Sec s U.1 →+* T.B₀) (hf : spMap f ≫ affPt s U = T.x)
    (z : Fin d → T.B) (hz : ∀ k, T.π (z k) = f (t (MvPolynomial.X k))) :
    ∃ j : bas s U ⟶ T, ∀ k, j.φ (t (MvPolynomial.X k)) = z k := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_lift_of_coord» := P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_of_coord_a46bdd1e29d1
