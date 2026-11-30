-- Prove2me | Theorems.hex_8c.hex_c7.Thm_GlobalTheory_LamTie_LamDat_Teich_not_mul_del
-- name    : GlobalTheory.LamTie.LamDat.Teich.not_mul_del
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:04.923802+00:00
-- url     : https://prove2.me/theorems/8cc7577b-f05e-5d87-978b-4a96f572d406
-- title:
--   Teich: not mul del
-- statement:
--   The Teich construction uses the not mul del property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NotTeichTrivOfIsDelta.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NotTeichTrivOfIsDelta.lean#L94-L98

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
open GlobalTheory.LamTie.LamDat
variable {D : D7} (Z : LamDat D)
variable {Z}

theorem GlobalTheory.LamTie.LamDat.Teich.not_mul_del (h : Z.Teich) (a : Fin D.R.m) {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : OverP D.host D.host.pde w) :
    ¬ TeichTriv D.host (Z.chi a * Z.C.del) := by sorry
