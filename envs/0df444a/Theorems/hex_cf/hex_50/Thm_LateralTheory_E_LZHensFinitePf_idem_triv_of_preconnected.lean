-- Prove2me | Theorems.hex_cf.hex_50.Thm_LateralTheory_E_LZHensFinitePf_idem_triv_of_preconnected
-- name    : LateralTheory.E.LZHensFinitePf.idem_triv_of_preconnected
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:15.135343+00:00
-- url     : https://prove2.me/theorems/cf508e46-58e5-53c8-b6ef-93cdaf6a178b
-- title:
--   LZHens Finite Pf: idem triv of preconnected
-- statement:
--   The LZHens Finite Pf construction uses the idem triv of preconnected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZHensFinitePf.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZHensFinitePf.lean#L18-L36

import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_fd.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LZHensFinitePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.LZHensFinitePf

theorem LateralTheory.E.LZHensFinitePf.idem_triv_of_preconnected (R : Type) [CommRing R] [PreconnectedSpace (PrimeSpectrum R)]
    (e : R) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by sorry
