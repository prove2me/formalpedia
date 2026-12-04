-- Prove2me | Theorems.hex_61.hex_81.Thm_GlobalTheory_TateTopCompare_clause_iff
-- name    : GlobalTheory.TateTopCompare.clause_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:52:03.207938+00:00
-- url     : https://prove2.me/theorems/61819e97-f062-5d54-9ea5-65ebabef7ecd
-- title:
--   Tate Top Compare: clause iff
-- statement:
--   The Tate Top Compare construction uses the clause iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L282-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TateH2IffAllFiniteExtensions.lean#L282-L295

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_c9.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TateLocalDualityTopDegree
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateTopCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.TateLocalDualityDegreeTwo
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K : FinExt l)

theorem GlobalTheory.TateTopCompare.clause_iff {LL O : Type} [Field LL] [Algebra ℚ_[l] LL] [CommRing O] [Algebra O LL]
    (hinj : Function.Injective (algebraMap O LL)) (L' : FinExt l) (φ : LL ≃ₐ[ℚ_[l]] ↥L'.1)
    (hφ : ∀ x, x ∈ Set.range (algebraMap O LL) ↔ φ x ∈ OL L')
    (L1 : Lattice (O := O) (charRep (cycLL (P.PD K) LL)))
    (hL : L1.T = LinearMap.range (Algebra.linearMap O LL)) :
    Nonempty (ReciprocityTheory.Def.H2 (repD L1) ⊤ ≃ₗ[O] (LL ⧸ L1.T)) ↔ TateLocalDualityDegreeTwoAt P K L' := by sorry
