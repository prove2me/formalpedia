-- Prove2me | Theorems.hex_5b.hex_10.Thm_Formalism_MainNotions_PlaneGram_Br_phDeg_mem
-- name    : Formalism.MainNotions.PlaneGram.Br.phDeg_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:47:15.995521+00:00
-- url     : https://prove2.me/theorems/5b102ed8-cfc0-50a3-8de6-57943260c78d
-- title:
--   Br: ph Deg mem
-- statement:
--   The Br construction uses the ph Deg mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L698-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L698-L716

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)

theorem Formalism.MainNotions.PlaneGram.Br.phDeg_mem (G0 : MvPolynomial (PlaneGramData.ML J Dt.nL r × Fin r) (G.KK O))
    (h : (toData Dt).PhDeg p (rename (Prod.map (fM Dt) id) G0)) (mo) (hmo : mo ∈ G0.support) :
    Dt.ph (monomial mo 1) ∈ G.Pol (G.KK O) r Dt.d := by sorry
