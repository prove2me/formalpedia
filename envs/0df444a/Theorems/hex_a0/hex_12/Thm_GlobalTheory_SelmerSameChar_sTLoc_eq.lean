-- Prove2me | Theorems.hex_a0.hex_12.Thm_GlobalTheory_SelmerSameChar_sTLoc_eq
-- name    : GlobalTheory.SelmerSameChar.sTLoc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:51:59.839254+00:00
-- url     : https://prove2.me/theorems/a0121d04-d17e-51f3-b204-6efb93ca4d7a
-- title:
--   Selmer Same Char: s TLoc eq
-- statement:
--   The Selmer Same Char construction uses the s TLoc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocalHomOfNatCast.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocalHomOfNatCast.lean#L55-L65

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_48.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SameCharacterCommonExtension
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Definitions.hex_11.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalHomOfNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions GlobalTheory.TwistedSelmerCompare
open GlobalTheory GlobalTheory.SelmerSameChar
variable (D : D7)

theorem GlobalTheory.SelmerSameChar.sTLoc_eq : ∀ (D : D7) (a : D.nd.Loc) (s : D.ntw.Sig (D.ntw.twOf a)) (k : ℕ) (ψ : Formalism.MainNotions.N.GE D.nd →* (D.ntw.Ok (D.ntw.twOf a) k)ˣ), GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.SameChar (D.ntw.twist₂ a) (GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.toOk D.ntw (D.ntw.twOf a) k) (D.ntw.psiL a) ψ → GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.sTLoc D a s = GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.sT D.loc D.ntwbr (D.ntw.twOf a) s (D.nd.Q a) (GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.toOk D.ntw (D.ntw.twOf a) k) (GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.toOk_inj D.ntw (D.ntw.twOf a) k) ψ := by sorry
