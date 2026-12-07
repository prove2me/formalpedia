-- Prove2me | Theorems.hex_80.hex_4e.Thm_GlobalTheory_T_local_whittaker_central_character
-- name    : GlobalTheory.T.local_whittaker_central_character
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:53:41.534983+00:00
-- url     : https://prove2.me/theorems/804e2ced-a215-5cb6-bf3a-fa4eb8d3896b
-- title:
--   T: local whittaker central character
-- statement:
--   The T construction uses the local whittaker central character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWhittakerCentralCharacterStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalWhittakerCentralCharacterStatement.lean#L14-L15

import Mathlib
import Definitions.hex_81.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWhittakerCentralCharacter
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_5f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWhittakerCentralCharacterStatement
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
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.CenTheta
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_whittaker_central_character : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (m : LM c v), m.ok → ∀ (a : (Qv v)ˣ) (g : GL (Fin 2) (Qv v)), m.W (dg2 a a * g) = omW m a * m.W g := by sorry
