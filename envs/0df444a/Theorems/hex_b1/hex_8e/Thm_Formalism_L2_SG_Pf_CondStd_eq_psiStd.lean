-- Prove2me | Theorems.hex_b1.hex_8e.Thm_Formalism_L2_SG_Pf_CondStd_eq_psiStd
-- name    : Formalism.L2.SG.Pf.CondStd.eq_psiStd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:11.74828+00:00
-- url     : https://prove2.me/theorems/b18e0f68-ce61-57a2-9026-ccaf7304fc78
-- title:
--   Cond Std: eq psi Std
-- statement:
--   The Cond Std construction uses the eq psi Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/CondStd.lean#L58-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/CondStd.lean#L58-L111

import Mathlib
import Definitions.hex_20.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_StdChar
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CondStd
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
open Formalism.L2.SG.Pf.StdChar

theorem Formalism.L2.SG.Pf.CondStd.eq_psiStd (ψ : AddChar (AF F) ℂ) (h1 : IsCharAF F ψ) (h2 : Formalism.L2.SG.LocVol.IsStdChar ψ) (x : AF F) :
    ψ x = psiStd F x := by sorry
