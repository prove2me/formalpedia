-- Prove2me | Theorems.hex_ac.hex_04.Thm_Formalism_L2_Col_ChIdx_exists_low
-- name    : Formalism.L2.Col.ChIdx.exists_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:32:31.187663+00:00
-- url     : https://prove2.me/theorems/ac04d740-574d-5c9a-b960-7d3408d46a50
-- title:
--   Ch Idx: exists low
-- statement:
--   The Ch Idx construction uses the exists low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WithTopLevGTop.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WithTopLevGTop.lean#L33-L37

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_47.hex_5f.Def_Formalism_LocalToGlobal_Columns_WithTopLevGTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Q : Finset (HeightOneSpectrum (𝓞 X.E))}
variable (L : ChIdx X Pr R Q) (m2 : ℕ) (Λt : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Θt : ∀ j, LevQFam X.E X.K (R.N j) Q)

theorem Formalism.L2.Col.ChIdx.exists_low {j : ℕ} (hj : j ≤ m2 + 1) (b : (L.withTop m2 Λt Θt).β j) : ∃ b', b = ChIdx.low L m2 Λt Θt hj b' := by sorry
