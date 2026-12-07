-- Prove2me | Theorems.hex_60.hex_29.Thm_GlobalTheory_T_galoisRepsCusp_of_adm2
-- name    : GlobalTheory.T.galoisRepsCusp_of_adm2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:44:27.398086+00:00
-- url     : https://prove2.me/theorems/6029ca86-ece5-54be-83f1-da14ddf1efd5
-- title:
--   T: galois Reps Cusp of adm2
-- statement:
--   The T construction uses the galois Reps Cusp of adm2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/GaloisRepsCuspidal.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/GaloisRepsCuspidal.lean#L11-L12

import Definitions.hex_3f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepsCuspidalStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MainAltAltAltTer
import Definitions.hex_2a.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GaloisRepsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.galoisRepsCusp_of_adm2 : ∀ D : D7, _root_.Formalism.MainNotions.SumRepresentations.adm2_alt D → GlobalTheory.BlockComplement.GaloisRepsCusp D := by sorry
