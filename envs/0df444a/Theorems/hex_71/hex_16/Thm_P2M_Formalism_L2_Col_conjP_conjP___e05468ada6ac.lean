-- Prove2me | Theorems.hex_71.hex_16.Thm_P2M_Formalism_L2_Col_conjP_conjP___e05468ada6ac
-- name    : P2M_Formalism_L2_Col_conjP_conjP___e05468ada6ac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:07.657635+00:00
-- url     : https://prove2.me/theorems/7116593e-ca8d-5fff-8877-5cc6ad6de407
-- title:
--   P2 M Formalism L2 Col conj P conj P   e05468ada6ac: P2 M Formalism L2 Col conj P conj P   e05468ada6ac
-- statement:
--   The P2 M Formalism L2 Col conj P conj P   e05468ada6ac construction uses the P2 M Formalism L2 Col conj P conj P   e05468ada6ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L189-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean#L189-L192

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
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
variable {X : Fields} {Pr : Primes X}

theorem P2M_Formalism_L2_Col_conjP_conjP___e05468ada6ac (P : HeightOneSpectrum (𝓞 X.E)) : conjPrime₂ (conjPrime₂ P) = P := by sorry

alias «Formalism».«L2».«Col».«conjP_conjP'₂» := P2M_Formalism_L2_Col_conjP_conjP___e05468ada6ac
