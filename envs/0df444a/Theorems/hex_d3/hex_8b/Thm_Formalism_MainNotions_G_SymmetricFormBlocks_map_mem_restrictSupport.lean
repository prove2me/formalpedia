-- Prove2me | Theorems.hex_d3.hex_8b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_map_mem_restrictSupport
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.map_mem_restrictSupport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:24.804023+00:00
-- url     : https://prove2.me/theorems/d38b495f-cd22-4c4a-8b44-58b4b49e6b93
-- title:
--   Symmetric Form Blocks: map mem restrict Support
-- statement:
--   The Symmetric Form Blocks construction uses the map mem restrict Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH2BaseChange.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/StructureSheafH2BaseChange.lean#L38-L41

import Definitions.hex_b9.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH1BaseChange
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (ι : ℚ_[p] →+* KK O)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.map_mem_restrictSupport {σ : Type} {s : Set (σ →₀ ℕ)} (F : MvPolynomial σ ℚ_[p])
    (hF : F ∈ restrictSupport ℚ_[p] s) : map ι F ∈ restrictSupport (KK O) s := by sorry
