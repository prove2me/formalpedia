-- Prove2me | Theorems.hex_49.hex_7d.Thm_GlobalTheory_PermUnif_permCLE_permP
-- name    : GlobalTheory.PermUnif.permCLE_permP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:59:39.314726+00:00
-- url     : https://prove2.me/theorems/497d9bed-d548-5090-ad95-22f19d6aba05
-- title:
--   Perm Unif: perm CLE perm P
-- statement:
--   The Perm Unif construction uses the perm CLE perm P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FamilyUniformisationPointsEqMarkedIsometry.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FamilyUniformisationPointsEqMarkedIsometry.lean#L38-L39

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecEqZeroOfComplex
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Definitions.hex_d5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FamilyUniformisationPointsEqMarkedIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix
noncomputable section
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.PermUnif
variable {g g' : ℕ}

theorem GlobalTheory.PermUnif.permCLE_permP {L : Type} [AddCommGroup L] (π : Fin g ≃ Fin g') (P : L →+ (Fin g → ℂ)) (a : L) :
    permCLE π (permP π P a) = P a := by sorry
