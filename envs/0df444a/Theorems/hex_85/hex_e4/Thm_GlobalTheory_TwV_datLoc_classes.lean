-- Prove2me | Theorems.hex_85.hex_e4.Thm_GlobalTheory_TwV_datLoc_classes
-- name    : GlobalTheory.TwV.datLoc_classes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:40:50.368562+00:00
-- url     : https://prove2.me/theorems/85e48591-d012-5403-873c-c115f0cb210d
-- title:
--   Tw V: dat Loc classes
-- statement:
--   The Tw V construction uses the dat Loc classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumPairClassesExplicit.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumPairClassesExplicit.lean#L16-L38

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitaryStatement
import Definitions.hex_e9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeTranslateEqImageClassLatticeStatement
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumRationalTranslatesVsClassesStatement
import Definitions.hex_29.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelPreservedUnitaryLatticeChangesStatement
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwV.datLoc_classes : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ Xi muT, AdLawAt A dtU a Xi muT → ∀ i (hi : i + 1 ≤ D.R.m) c c', DatLoc D t.cc (ssRec t u μ) (t.rd u μ).lev (t.seam.lat ((t.rd u μ).N i c)) (t.seam.lat ((t.rd u μ).N (i + 1) c')) (fun x => (t.rd u μ).Xi i c c' (seamHom t.seam x))) := by sorry
