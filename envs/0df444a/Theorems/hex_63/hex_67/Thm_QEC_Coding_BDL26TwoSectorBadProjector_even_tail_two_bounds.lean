-- Prove2me | Theorems.hex_63.hex_67.Thm_QEC_Coding_BDL26TwoSectorBadProjector_even_tail_two_bounds
-- name    : QEC.Coding.BDL26TwoSectorBadProjector.even_tail_two_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T14:28:11.350612+00:00
-- url     : https://prove2.me/theorems/63676e25-e000-48e7-a141-48470f3b04d8
-- title:
--   BDL26 Two Sector Bad Projector: even tail two bounds
-- statement:
--   The BDL26 Two Sector Bad Projector construction uses the even tail two bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/TwoSectorBadProjector.lean#L193-L197
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/TwoSectorBadProjector.lean#L193-L197

import Definitions.hex_b5.hex_03.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_Gibbs
import Definitions.hex_ec.hex_8c.Def_QEC_Coding_CSS_GibbsSyndrome_Selection
import Definitions.hex_ff.hex_8e.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_TwoSectorBadProjector
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TwoSectorBadProjector
open Classical Semantics BDL26FiniteTannerSquare BDL26CSSHamiltonian
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26TwoSectorBadProjector._p2m_local_instance_06cc962c0b_24
attribute [local instance] QEC.Coding.BDL26TwoSectorBadProjector._p2m_local_instance_06cc962c0b_25

theorem QEC.Coding.BDL26TwoSectorBadProjector.even_tail_two_bounds (k : Nat) (β εX εZ : ℝ)
    (BX : Finset (XImage S (2*k))) (BZ : Finset (ZImage S (2*k)))
    (hX : pX S (2*k) β BX ≤ εX) (hZ : pZ S (2*k) β BZ ≤ εZ) :
    clbtGibbsTailMass (Pjoint S (2*k) BX BZ) (gibbs S (2*k) β) ≤ εX+εZ := by sorry
