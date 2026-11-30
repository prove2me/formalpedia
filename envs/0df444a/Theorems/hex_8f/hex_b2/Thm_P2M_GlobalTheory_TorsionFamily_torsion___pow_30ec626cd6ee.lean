-- Prove2me | Theorems.hex_8f.hex_b2.Thm_P2M_GlobalTheory_TorsionFamily_torsion___pow_30ec626cd6ee
-- name    : P2M_GlobalTheory_TorsionFamily_torsion___pow_30ec626cd6ee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:41:38.043176+00:00
-- url     : https://prove2.me/theorems/8fb2f6d4-f42b-507d-abe2-886b35312815
-- title:
--   P2 M Global Theory Torsion Family torsion   pow 30ec626cd6ee: P2 M Global Theory Torsion Family torsion   pow 30ec626cd6ee
-- statement:
--   The P2 M Global Theory Torsion Family torsion   pow 30ec626cd6ee construction uses the P2 M Global Theory Torsion Family torsion   pow 30ec626cd6ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTorsionFamily.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTorsionFamily.lean#L26-L28

import Mathlib
import Definitions.hex_94.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompPowPts
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_a6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTorsionFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.TorsionFamily
variable {S : Scheme.{0}}

theorem P2M_GlobalTheory_TorsionFamily_torsion___pow_30ec626cd6ee (G : Over S) [GrpObj G] (n : ℕ) : torsion.ι G n ^ n = 1 := by sorry

alias «GlobalTheory».«TorsionFamily».«torsion_ι_pow» := P2M_GlobalTheory_TorsionFamily_torsion___pow_30ec626cd6ee
