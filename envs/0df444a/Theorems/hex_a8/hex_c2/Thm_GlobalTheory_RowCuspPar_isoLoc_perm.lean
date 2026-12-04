-- Prove2me | Theorems.hex_a8.hex_c2.Thm_GlobalTheory_RowCuspPar_isoLoc_perm
-- name    : GlobalTheory.RowCuspPar.isoLoc_perm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:32:15.021947+00:00
-- url     : https://prove2.me/theorems/a8c244ce-ffda-5cb1-8ea3-d5d5d848c7b0
-- title:
--   Row Cusp Par: iso Loc perm
-- statement:
--   The Row Cusp Par construction uses the iso Loc perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcPartsTempered.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcPartsTempered.lean#L77-L86

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_42.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeSplitOne
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitLiftOfLiftParam
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcPartsTempered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowCuspPar
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
variable (D : D7)
variable {D}
open GlobalTheory.HeightCounting

theorem GlobalTheory.RowCuspPar.isoLoc_perm {Pa Pb : List (Part D.naut.CG)} (h : Pa.Perm Pb) (w : PlE D.host) :
    isoLoc D.nd D.naut Pa w = isoLoc D.nd D.naut Pb w := by sorry
