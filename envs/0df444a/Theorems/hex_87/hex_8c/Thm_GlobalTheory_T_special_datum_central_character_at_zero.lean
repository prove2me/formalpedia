-- Prove2me | Theorems.hex_87.hex_8c.Thm_GlobalTheory_T_special_datum_central_character_at_zero
-- name    : GlobalTheory.T.special_datum_central_character_at_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:38.449652+00:00
-- url     : https://prove2.me/theorems/878c7216-91a7-577b-b793-6b79ca9feac8
-- title:
--   T: special datum central character at zero
-- statement:
--   The T construction uses the special datum central character at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialDatumCentralCharacterAtZeroStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialDatumCentralCharacterAtZeroStatement.lean#L14-L15

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialDatumCentralCharacterAtZero
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialDatumCentralCharacterAtZeroStatement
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

theorem GlobalTheory.T.special_datum_central_character_at_zero : ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K) (v : Pl) (m : LM c v), m.ok → m.IsSp → ∀ (a : (Qv v)ˣ) (g : GL (Fin 2) (Qv v)), m.val (dg2 a a * g) 0 = om0 m a * m.val g 0 := by sorry
