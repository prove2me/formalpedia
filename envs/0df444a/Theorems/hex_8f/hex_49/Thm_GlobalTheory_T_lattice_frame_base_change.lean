-- Prove2me | Theorems.hex_8f.hex_49.Thm_GlobalTheory_T_lattice_frame_base_change
-- name    : GlobalTheory.T.lattice_frame_base_change
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:50:41.261728+00:00
-- url     : https://prove2.me/theorems/8f4976a5-3560-516f-8489-0b975dcb8206
-- title:
--   T: lattice frame base change
-- statement:
--   The T construction uses the lattice frame base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFrameBaseChangeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeFrameBaseChangeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFrameBaseChange
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_ed.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFrameBaseChangeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_frame_base_change : ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (m : ℕ) (L : Submodule (𝓞 K) (Fin m → K)) (r : ℕ) (v : Fin r → Fin m → K), IsFrame K L v → IsFrame K' (latBC K' L) (fun j i => algebraMap K K' (v j i)) := by sorry
