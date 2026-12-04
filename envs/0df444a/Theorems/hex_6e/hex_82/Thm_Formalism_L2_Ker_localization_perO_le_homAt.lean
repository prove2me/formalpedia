-- Prove2me | Theorems.hex_6e.hex_82.Thm_Formalism_L2_Ker_localization_perO_le_homAt
-- name    : Formalism.L2.Ker.localization_perO_le_homAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:45:59.969038+00:00
-- url     : https://prove2.me/theorems/6e82ef25-66c4-5cde-b580-1080669dd50d
-- title:
--   Ker: localization per O le hom At
-- statement:
--   The Ker construction uses the localization per O le hom At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L979-L1003
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L979-L1003

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}

theorem Formalism.L2.Ker.localization_perO_le_homAt (AA0 : Submodule (𝓞 E) E) (N : Submodule (𝓞 E) (Sp E a)) (N' : Submodule (𝓞 E) (Sp E b))
    {P : HeightOneSpectrum (𝓞 E)} (hAA : localization₂ P.asIdeal AA0 = localization₂ P.asIdeal (1 : Submodule (𝓞 E) E)) {w : HomE E a b}
    (hw : w ∈ localization₂ P.asIdeal (perO AA0 N N')) : ∀ y ∈ localization₂ P.asIdeal N, w y ∈ localization₂ P.asIdeal N' := by sorry
