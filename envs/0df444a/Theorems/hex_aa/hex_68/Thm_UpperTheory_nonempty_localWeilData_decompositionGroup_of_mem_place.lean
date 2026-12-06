-- Prove2me | Theorems.hex_aa.hex_68.Thm_UpperTheory_nonempty_localWeilData_decompositionGroup_of_mem_place
-- name    : UpperTheory.nonempty_localWeilData_decompositionGroup_of_mem_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:14:25.717771+00:00
-- url     : https://prove2.me/theorems/aa6887e1-3a95-598c-818f-e58fd1e6bc0f
-- title:
--   Upper Theory: nonempty local Weil Data decomposition Group of mem place
-- statement:
--   The Upper Theory construction uses the nonempty local Weil Data decomposition Group of mem place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/NonemptyLocalWeilDataDecompositionGroupOfMemPlac.lean#L82-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/NonemptyLocalWeilDataDecompositionGroupOfMemPlac.lean#L82-L109

import Definitions.hex_11.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LamLocal
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_f5.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_NonemptyLocalWeilDataDecompositionGroupOfMemPlac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism.BasicNotions.Loc

theorem UpperTheory.nonempty_localWeilData_decompositionGroup_of_mem_place :
    ∀ (l : ℕ) [Fact l.Prime] {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosure F Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 F)), IsPlaceOver A w → ((l : ℕ) : 𝓞 F) ∈ w.asIdeal → Nonempty (UpperTheory.V.W.LocAb l (Dec (F := F) A) ((Ine (F := F) A).subgroupOf (Dec (F := F) A)) (locDeg w)) := by sorry
