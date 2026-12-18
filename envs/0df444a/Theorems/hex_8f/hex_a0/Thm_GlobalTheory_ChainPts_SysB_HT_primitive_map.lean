-- Prove2me | Theorems.hex_8f.hex_a0.Thm_GlobalTheory_ChainPts_SysB_HT_primitive_map
-- name    : GlobalTheory.ChainPts.SysB.HT.primitive_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:21:18.086728+00:00
-- url     : https://prove2.me/theorems/8fa08469-f289-5986-a1dd-c36df901d2c3
-- title:
--   HT: primitive map
-- statement:
--   The HT construction uses the primitive map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCombInt.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCombInt.lean#L32-L35

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaRingStatement
import Definitions.hex_85.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharEqOfEqOnTorsion
import Definitions.hex_6b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCharExtendsDivisibleLevel
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_fd.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCombInt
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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.GroupBplus GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.HT

theorem GlobalTheory.ChainPts.SysB.HT.primitive_map {A K : Type} [CommRing A] [IsDomain A] [Field K] {p : ℕ} [hp : Fact p.Prime] (h0 : (p : K) ≠ 0)
    (f : A →+* K) {ζ : A} (h : IsPrimitiveRoot ζ p) : IsPrimitiveRoot (f ζ) p := by sorry
