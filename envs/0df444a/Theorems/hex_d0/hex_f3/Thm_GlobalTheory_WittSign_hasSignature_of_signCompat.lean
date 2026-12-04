-- Prove2me | Theorems.hex_d0.hex_f3.Thm_GlobalTheory_WittSign_hasSignature_of_signCompat
-- name    : GlobalTheory.WittSign.hasSignature_of_signCompat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:27:05.427759+00:00
-- url     : https://prove2.me/theorems/d0f3ced9-aa00-5bf2-8148-b99d36508c17
-- title:
--   Witt Sign: has Signature of sign Compat
-- statement:
--   The Witt Sign construction uses the has Signature of sign Compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignCompatibleNumberingOfWittTowerLower.lean#L33-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SignCompatibleNumberingOfWittTowerLower.lean#L33-L53

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSignatureFromBlocks
import Definitions.hex_91.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameExistsSignCompat
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignCompatibleNumberingOfWittTowerLower
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.WittSign
open GlobalTheory.FrameComplement

theorem GlobalTheory.WittSign.hasSignature_of_signCompat {n p q : ℕ} {ε : Fin n → Bool} {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    {e : Fin p ⊕ Fin q ≃ Fin n} (he : SignCompat ε e) : Formalism.UG.HasSignature (Pᴴ * Formalism.REAL.Jm ε * P) p q := by sorry
