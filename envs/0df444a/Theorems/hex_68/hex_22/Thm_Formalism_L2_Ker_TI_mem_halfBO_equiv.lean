-- Prove2me | Theorems.hex_68.hex_22.Thm_Formalism_L2_Ker_TI_mem_halfBO_equiv
-- name    : Formalism.L2.Ker.TI.mem_halfBO_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:38.472734+00:00
-- url     : https://prove2.me/theorems/6822b084-e446-5e07-bff1-bd8a6ccef033
-- title:
--   TI: mem half BO equiv
-- statement:
--   The TI construction uses the mem half BO equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MemHalfBOEquiv.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/HermitianHalfLattice/MemHalfBOEquiv.lean#L46-L49

import Mathlib
import Definitions.hex_75.hex_9d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_ConjHSymmApply
import Definitions.hex_1f.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivGen
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_33.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_HermitianHalfLattice_MemHalfBOEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TI
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]

theorem Formalism.L2.Ker.TI.mem_halfBO_equiv {a b : ℕ} (φ : HomE E a b ≃ₗ[E] HomE E a b) {M M' : Submodule (𝓞 E) (HomE E a b)}
    (hM : ∀ y, y ∈ M' ↔ φ.symm y ∈ M) (SS : Finset (HeightOneSpectrum (𝓞 E))) (c : ℕ) (y : HomE E a b) :
    y ∈ halfBO SS M' c ↔ φ.symm y ∈ halfBO SS M c := by sorry
