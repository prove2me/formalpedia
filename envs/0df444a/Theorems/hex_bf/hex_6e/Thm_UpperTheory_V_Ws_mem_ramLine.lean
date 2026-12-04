-- Prove2me | Theorems.hex_bf.hex_6e.Thm_UpperTheory_V_Ws_mem_ramLine
-- name    : UpperTheory.V.Ws.mem_ramLine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:21:14.684874+00:00
-- url     : https://prove2.me/theorems/bf6ef3ed-f1b0-5ad5-935d-24a71460eba1
-- title:
--   Ws: mem ram Line
-- statement:
--   The Ws construction uses the mem ram Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/RamifiedLineCharacters/MemRamLine.lean#L85-L91

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_91.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RamifiedLineCharacters_MemRamLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws

theorem UpperTheory.V.Ws.mem_ramLine {R D M : Type} [CommRing R] [Group D] [TopologicalSpace D] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [DiscreteTopology M] (ρ : Representation R D M) (I : Subgroup D) (m0 : M) (x : H1 ρ) :
    x ∈ ramLine ρ I m0 ↔ ∃ f : Z1 ρ, (∀ g ∈ I, f.1 g ∈ Submodule.span R {m0}) ∧ Submodule.Quotient.mk f = x := by sorry
