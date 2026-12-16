-- Prove2me | Theorems.hex_70.hex_53.Thm_GlobalTheory_FlagEmb_LeftInv_change
-- name    : GlobalTheory.FlagEmb.LeftInv.change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:19:53.450042+00:00
-- url     : https://prove2.me/theorems/70537ea8-9bee-50dd-aa00-24b9bba49343
-- title:
--   Left Inv: change
-- statement:
--   The Left Inv construction uses the change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineRefinementLieEmbedding.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineRefinementLieEmbedding.lean#L12-L27

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_a5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearImageStatement
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_10.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineRefinementLieEmbedding
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb

theorem GlobalTheory.FlagEmb.LeftInv.change {S : Type} [CommRing S] {M n m : ℕ} {D C : Fin m → Fin M → S} (h : LeftInv D C)
    {U : Fin n → Fin M → S} (a : Fin m → Fin n → S) (b : Fin n → Fin m → S) (hU : ∀ z, U z = ∑ j, b z j • C j)
    (hab : ∀ z z', ∑ j, a j z * b z' j = if z = z' then 1 else 0) :
    LeftInv (fun z => ∑ j, a j z • D j) U := by sorry
