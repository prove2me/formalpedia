-- Prove2me | Theorems.hex_54.hex_59.Thm_GlobalTheory_TamOne_coe_intLoc_eq_locOrder
-- name    : GlobalTheory.TamOne.coe_intLoc_eq_locOrder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:15.081647+00:00
-- url     : https://prove2.me/theorems/5459438d-87d1-5ac3-81b7-bb4a3c486436
-- title:
--   Tam One: coe int Loc eq loc Order
-- statement:
--   The Tam One construction uses the coe int Loc eq loc Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitaryConjugateTranspose.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalUnitaryConjugateTranspose.lean#L15-L45

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_38.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitaryConjugateTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.TamOne.coe_intLoc_eq_locOrder (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) :
    ((intLoc (maximalRealSubfield E) E v : Subring _) :
        Set (Fv (maximalRealSubfield E) v ⊗[maximalRealSubfield E] E)) =
      ((GlobalTheory.SelfDualGenus.locOrder v : Subalgebra _ _) : Set (GlobalTheory.SelfDualGenus.LocAlg v)) := by sorry
