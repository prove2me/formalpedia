-- Prove2me | Theorems.hex_a6.hex_31.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fock_smul_both
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.fock_smul_both
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:48:07.517679+00:00
-- url     : https://prove2.me/theorems/a6317a3e-b83b-5847-a53c-68b932b7db5d
-- title:
--   Symmetric Form Blocks: fock smul both
-- statement:
--   The Symmetric Form Blocks construction uses the fock smul both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockBoundOfDualFamilies.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/BlockBoundOfDualFamilies.lean#L68-L70

import Definitions.hex_8e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemIntPolIff
import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.SymmetricFormBlocks.fock_smul_both {σ : Type} (a : KK O) (A B : MvPolynomial σ (KK O)) :
    fock (a • A) (a • B) = a * (a * fock A B) := by sorry
