-- Prove2me | Theorems.hex_bb.hex_63.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_pol_mul
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_pol_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:09.444511+00:00
-- url     : https://prove2.me/theorems/bb63c777-585d-5606-8d90-2b4ed173b15e
-- title:
--   symbol Generator Data: dv pol mul
-- statement:
--   The symbol Generator Data construction uses the dv pol mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L68-L70

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_pol_mul (φ ψ : MvPolynomial (ι × Fin n) R) (e d : ι → ℕ) (hφ : φ ∈ Pol R n e) (hψ : ψ ∈ Pol R n d) :
    φ * ψ ∈ Pol R n (e + d) := by sorry
