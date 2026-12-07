-- Prove2me | Theorems.hex_d8.hex_be.Thm_GlobalTheory_CompanionTheory_CenTheta_val_zero_central_sp
-- name    : GlobalTheory.CompanionTheory.CenTheta.val_zero_central_sp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:47:58.562582+00:00
-- url     : https://prove2.me/theorems/d8bebfc1-88b1-545a-a092-6f63e96a53e9
-- title:
--   Cen Theta: val zero central sp
-- statement:
--   The Cen Theta construction uses the val zero central sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialDatumCentralCharacterAtZero.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialDatumCentralCharacterAtZero.lean#L25-L36

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_cd.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentralCharacterHypothesis
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Definitions.hex_f1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialDatumCentralCharacterAtZero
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CenTheta

theorem GlobalTheory.CompanionTheory.CenTheta.val_zero_central_sp : ∀ (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K) (v : Pl)
    (m : LM c v), m.ok → m.IsSp → ∀ (a : (Qv v)ˣ) (g : GL (Fin 2) (Qv v)),
      m.val (dg2 a a * g) 0 = om0 m a * m.val g 0 := by sorry
