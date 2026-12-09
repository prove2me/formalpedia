-- Prove2me | Theorems.hex_ac.hex_89.Thm_Formalism_L2_Ker_hq_LLz
-- name    : Formalism.L2.Ker.hq_LLz
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:01:39.546419+00:00
-- url     : https://prove2.me/theorems/ac8984bf-d49d-5c62-bb95-67bb92b3ad17
-- title:
--   Ker: hq LLz
-- statement:
--   The Ker construction uses the hq LLz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L326-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/TopLawQ.lean#L326-L331

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col

theorem Formalism.L2.Ker.hq_LLz {k : Type} [CommRing k] {n r d : ℕ} {M : GL (Fin n) k} (hM : M ∈ HQ k n r d) :
    LLz r (M : Matrix (Fin n) (Fin n) k) := by sorry
