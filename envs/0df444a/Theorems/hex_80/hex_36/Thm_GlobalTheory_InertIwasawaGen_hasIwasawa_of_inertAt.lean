-- Prove2me | Theorems.hex_80.hex_36.Thm_GlobalTheory_InertIwasawaGen_hasIwasawa_of_inertAt
-- name    : GlobalTheory.InertIwasawaGen.hasIwasawa_of_inertAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:02:32.498463+00:00
-- url     : https://prove2.me/theorems/8036d8b5-8974-58e1-86ed-6e59eb619663
-- title:
--   Inert Iwasawa Gen: has Iwasawa of inert At
-- statement:
--   The Inert Iwasawa Gen construction uses the has Iwasawa of inert At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GraphElementIwasawaInertPlace.lean#L36-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GraphElementIwasawaInertPlace.lean#L36-L56

import Mathlib
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GraphHeightLattice
import Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
import Definitions.hex_da.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GraphElementIwasawaInertPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.GraphHeightLattice
open Formalism.UG (GLint)
noncomputable section
open GlobalTheory GlobalTheory.InertIwasawaGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.LFun GlobalTheory.InertIwasawa

theorem GlobalTheory.InertIwasawaGen.hasIwasawa_of_inertAt {σ : E →ₐ[F] E} (hC : IsCMExt F E σ) {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
    (hQ : Q = dblGram finSumFinEquiv J) {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L]
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} (hw : Formalism.UG.IsInertAt F E v w)
    (hL : IsSelfDualAt σ J L v) : HasIwasawa σ Q (KFin σ Q L v) := by sorry
