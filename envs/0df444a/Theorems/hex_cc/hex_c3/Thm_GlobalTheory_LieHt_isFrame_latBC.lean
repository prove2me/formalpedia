-- Prove2me | Theorems.hex_cc.hex_c3.Thm_GlobalTheory_LieHt_isFrame_latBC
-- name    : GlobalTheory.LieHt.isFrame_latBC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:31:27.123274+00:00
-- url     : https://prove2.me/theorems/ccc3ba60-f171-5b51-b948-7f3812da2a4e
-- title:
--   Lie Ht: is Frame lat BC
-- statement:
--   The Lie Ht construction uses the is Frame lat BC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFrameBaseChange.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFrameBaseChange.lean#L9-L25

import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFrameBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory GlobalTheory.LieHt

theorem GlobalTheory.LieHt.isFrame_latBC (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (m : ℕ)
    (L : Submodule (𝓞 K) (Fin m → K)) (r : ℕ) (v : Fin r → Fin m → K) (hv : IsFrame K L v) :
    IsFrame K' (latBC K' L) (fun j i => algebraMap K K' (v j i)) := by sorry
