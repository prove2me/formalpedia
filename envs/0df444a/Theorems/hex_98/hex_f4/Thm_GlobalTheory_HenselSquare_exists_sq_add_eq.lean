-- Prove2me | Theorems.hex_98.hex_f4.Thm_GlobalTheory_HenselSquare_exists_sq_add_eq
-- name    : GlobalTheory.HenselSquare.exists_sq_add_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:17:38.121141+00:00
-- url     : https://prove2.me/theorems/98f41184-15f1-43da-830f-f60a280f7025
-- title:
--   Hensel Square: exists sq add eq
-- statement:
--   The Hensel Square construction uses the exists sq add eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSquareOneAddFourMul.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsSquareOneAddFourMul.lean#L41-L48

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSquareOneAddFourMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.HenselSquare
open IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial

theorem GlobalTheory.HenselSquare.exists_sq_add_eq {O : Type} [CommRing O] [Nontrivial O] (I : Ideal O) [HenselianRing O I]
    (z : O) (hz : z ∈ I) : ∃ s : O, s ^ 2 + s = z := by sorry
