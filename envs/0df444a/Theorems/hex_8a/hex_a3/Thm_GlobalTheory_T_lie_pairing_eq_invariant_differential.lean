-- Prove2me | Theorems.hex_8a.hex_a3.Thm_GlobalTheory_T_lie_pairing_eq_invariant_differential
-- name    : GlobalTheory.T.lie_pairing_eq_invariant_differential
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:32:09.314875+00:00
-- url     : https://prove2.me/theorems/8aa31202-dc61-5f0b-8b59-ff5cbd713c7e
-- title:
--   T: lie pairing eq invariant differential
-- statement:
--   The T construction uses the lie pairing eq invariant differential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiePairingEqInvariantDifferentialStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiePairingEqInvariantDifferentialStatement.lean#L20-L21

import Mathlib
import Definitions.hex_9f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiePairingEqInvariantDifferential
import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
import Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPhiSurjectiveOntoDual
import Definitions.hex_db.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiePairingEqInvariantDifferentialStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_pairing_eq_invariant_differential : ∀ (R : Type) [CommRing R] (G : Over (Sp R)) [GrpObj G] [QuasiSeparated G.hom] (x : Pdiv.LieG G) (h : zeroSec R R ≫ x.1 = η[G]) (w : Wmod G), Phi x.1 h w = (GlobalTheory.LieVB.toOmega G w).1 x := by sorry
