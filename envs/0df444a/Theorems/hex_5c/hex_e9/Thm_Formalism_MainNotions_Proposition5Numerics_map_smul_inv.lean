-- Prove2me | Theorems.hex_5c.hex_e9.Thm_Formalism_MainNotions_Proposition5Numerics_map_smul_inv
-- name    : Formalism.MainNotions.Proposition5Numerics.map_smul_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T19:36:23.064638+00:00
-- url     : https://prove2.me/theorems/5ce94f86-e8b8-5b7b-9920-cc42efce9d59
-- title:
--   Proposition5 Numerics: map smul inv
-- statement:
--   The Proposition5 Numerics construction uses the map smul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L93-L99

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] {ι : Type} {n : ℕ} [NeZero n]

theorem Formalism.MainNotions.Proposition5Numerics.map_smul_inv (c : O) (hc : c ≠ 0) (x : MvPolynomial (ι × Fin n) O) :
    MvPolynomial.map (algebraMap O (KK O)) x =
      (algebraMap O (KK O) c)⁻¹ • MvPolynomial.map (algebraMap O (KK O)) (c • x) := by sorry
