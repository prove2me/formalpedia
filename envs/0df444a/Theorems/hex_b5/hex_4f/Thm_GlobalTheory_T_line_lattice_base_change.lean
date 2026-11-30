-- Prove2me | Theorems.hex_b5.hex_4f.Thm_GlobalTheory_T_line_lattice_base_change
-- name    : GlobalTheory.T.line_lattice_base_change
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:43:04.649076+00:00
-- url     : https://prove2.me/theorems/b54f7160-54d9-5539-9464-732e43f15b0e
-- title:
--   T: line lattice base change
-- statement:
--   The T construction uses the line lattice base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineLatticeBaseChangeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineLatticeBaseChangeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_47.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineLatticeBaseChange
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineLatticeBaseChangeStatement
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

theorem GlobalTheory.T.line_lattice_base_change : ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (m : ℕ) (L : Submodule (𝓞 K) (Fin m → K)), L.FG → ∀ x : Fin m → K, latBC K' (lineLat L x) = lineLat (latBC K' L) (fun i => algebraMap K K' (x i)) := by sorry
