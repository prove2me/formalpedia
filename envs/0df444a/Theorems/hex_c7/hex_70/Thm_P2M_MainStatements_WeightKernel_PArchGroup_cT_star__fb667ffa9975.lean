-- Prove2me | Theorems.hex_c7.hex_70.Thm_P2M_MainStatements_WeightKernel_PArchGroup_cT_star__fb667ffa9975
-- name    : P2M_MainStatements_WeightKernel_PArchGroup_cT_star__fb667ffa9975
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:34.90752+00:00
-- url     : https://prove2.me/theorems/c770af91-ed70-53fd-8ec4-ed0dc87ec944
-- title:
--   P2 M Main Statements Weight Kernel PArch Group c T star  fb667ffa9975: P2 M Main Statements Weight Kernel PArch Group c T star  fb667ffa9975
-- statement:
--   The P2 M Main Statements Weight Kernel PArch Group c T star  fb667ffa9975 construction uses the P2 M Main Statements Weight Kernel PArch Group c T star  fb667ffa9975 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchGroup.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchGroup.lean#L15-L16

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_c1.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PArchGroup

theorem P2M_MainStatements_WeightKernel_PArchGroup_cT_star__fb667ffa9975 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by sorry

alias «MainStatements».«WeightKernel».«PArchGroup».«cT_star'» := P2M_MainStatements_WeightKernel_PArchGroup_cT_star__fb667ffa9975
