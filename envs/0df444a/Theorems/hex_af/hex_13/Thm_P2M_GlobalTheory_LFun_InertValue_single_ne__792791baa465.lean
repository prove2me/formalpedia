-- Prove2me | Theorems.hex_af.hex_13.Thm_P2M_GlobalTheory_LFun_InertValue_single_ne__792791baa465
-- name    : P2M_GlobalTheory_LFun_InertValue_single_ne__792791baa465
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:28.162134+00:00
-- url     : https://prove2.me/theorems/af1374eb-246a-5605-b6ee-7370163aff24
-- title:
--   P2 M Global Theory LFun Inert Value single ne  792791baa465: P2 M Global Theory LFun Inert Value single ne  792791baa465
-- statement:
--   The P2 M Global Theory LFun Inert Value single ne  792791baa465 construction uses the P2 M Global Theory LFun Inert Value single ne  792791baa465 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqValueEqOneAtInertPlaceOfRestrictsToQuadratic.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SqValueEqOneAtInertPlaceOfRestrictsToQuadratic.lean#L18-L21

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_32.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqValueEqOneAtInertPlaceOfRestrictsToQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.L2.Host (IsUnifAt atFin)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
open GlobalTheory.LFun.InertValue

theorem P2M_GlobalTheory_LFun_InertValue_single_ne__792791baa465 {K : Type} [Field K] [NumberField K] {P Q : HeightOneSpectrum (𝓞 K)} (h : Q ≠ P)
    (u : (P.adicCompletion K)ˣ) : (GlobalTheory.CMVal.single P u : FiniteAdeleRing (𝓞 K) K) Q = 1 := by sorry

alias «GlobalTheory».«LFun».«InertValue».«single_ne'» := P2M_GlobalTheory_LFun_InertValue_single_ne__792791baa465
