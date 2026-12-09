-- Prove2me | Theorems.hex_83.hex_a8.Thm_GlobalTheory_T_exists_moduliPoint_trivSqZeroExt_tangentBasis
-- name    : GlobalTheory.T.exists_moduliPoint_trivSqZeroExt_tangentBasis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:59:34.278656+00:00
-- url     : https://prove2.me/theorems/83a83a13-c444-51d9-b224-eb6437b76def
-- title:
--   T: exists moduli Point triv Sq Zero Ext tangent Basis
-- statement:
--   The T construction uses the exists moduli Point triv Sq Zero Ext tangent Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModuliPointTrivSqZeroExtTangentBasisStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsModuliPointTrivSqZeroExtTangentBasisStatement.lean#L9-L10

import Mathlib
import Definitions.hex_47.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModuliPointTrivSqZeroExtTangentBasis
import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModuliPointTrivSqZeroExtTangentBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_moduliPoint_trivSqZeroExt_tangentBasis : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K : Type) [Field K] [Algebra c.F K] (y : FrPt Xo c K) (ι : Type) [Fintype ι], Fintype.card ι = Dw.dim → ∃ X : Sp (TrivSqZeroExt K (ι → K)) ⟶ Xo.X, X ≫ Xo.s = sOf c _ ∧ spMap (TrivSqZeroExt.fstHom c.F K (ι → K)).toRingHom ≫ X = y.x ∧ Function.Injective (fun M : ι → K => spMap (GlobalTheory.FlagTan.dir c M).toRingHom ≫ X) := by sorry
