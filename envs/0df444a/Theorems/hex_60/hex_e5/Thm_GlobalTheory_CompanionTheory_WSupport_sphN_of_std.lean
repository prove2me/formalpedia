-- Prove2me | Theorems.hex_60.hex_e5.Thm_GlobalTheory_CompanionTheory_WSupport_sphN_of_std
-- name    : GlobalTheory.CompanionTheory.WSupport.sphN_of_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:34:56.111679+00:00
-- url     : https://prove2.me/theorems/60e52261-fdc4-5a1c-98ec-a9fb8e9eadf6
-- title:
--   WSupport: sph N of std
-- statement:
--   The WSupport construction uses the sph N of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportProperty.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSupportProperty.lean#L27-L39

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_12.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSphericalNumberField
import Definitions.hex_cf.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSphericalVectorTheta
import Definitions.hex_75.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilMaxCompactFixedVector
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedUnramifiedHypothesis
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_45.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedNormalizationLambda
import Definitions.hex_79.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSupportProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WSupport
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.WSupport.sphN_of_std (hS : Ad3.K.QuadraticBaseChangeGL3.Th.STDSPH K) (h2 : Module.finrank ℚ K = 2) {c : HeckeCharacter K} {v : Pl}
    (m : LM c v) (hok : m.ok) (hU : Unr c v) (hstd : m.std) : SphN m.W := by sorry
