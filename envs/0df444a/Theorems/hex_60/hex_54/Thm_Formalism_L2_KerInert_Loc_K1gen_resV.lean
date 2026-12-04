-- Prove2me | Theorems.hex_60.hex_54.Thm_Formalism_L2_KerInert_Loc_K1gen_resV
-- name    : Formalism.L2.KerInert.Loc.K1gen_resV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:22.502722+00:00
-- url     : https://prove2.me/theorems/6054d575-f3f0-551a-8d53-95a848b3a6fc
-- title:
--   Loc: K1gen res V
-- statement:
--   The Loc construction uses the K1gen res V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L330-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalLevelIsKOneAtT.lean#L330-L346

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.Loc.K1gen_resV {ι κ : Type} [Fintype ι] [Fintype κ] {K1 : Type} [Field K1] [Algebra (K0 p) K1] {R1 : Subring K1}
    {be : MvPowerSeries (Fin 2) (K0 p)} {g : κ → ι} (hg : Function.Injective g) {Th : MvPowerSeries (ι ⊕ ι) K1}
    (h : ExtensionGeneratorCondition p K1 R1 be Th) : ExtensionGeneratorCondition p K1 R1 be (resV (Sum.map g g) Th) := by sorry
