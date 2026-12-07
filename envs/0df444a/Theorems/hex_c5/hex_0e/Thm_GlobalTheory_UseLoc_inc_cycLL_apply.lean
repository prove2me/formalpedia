-- Prove2me | Theorems.hex_c5.hex_0e.Thm_GlobalTheory_UseLoc_inc_cycLL_apply
-- name    : GlobalTheory.UseLoc.inc_cycLL_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:24:43.063488+00:00
-- url     : https://prove2.me/theorems/c50e2129-4976-51a4-b918-0c0f54786304
-- title:
--   Use Loc: inc cyc LL apply
-- statement:
--   The Use Loc construction uses the inc cyc LL apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IncLocChiEpsUZpow.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IncLocChiEpsUZpow.lean#L22-L25

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_a2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsU
import Definitions.hex_64.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IncLocChiEpsUZpow
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)} {hw : w ∈ placesOver D.host.E (D.nd.l i)}

theorem GlobalTheory.UseLoc.inc_cycLL_apply (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (g) : Units.map C.inc.toMonoidHom (cycLL (Br.PD D.loc D.nbr i w hw) (Br.LL D.nbr i w hw) g) =
      cycLL (Br.PD D.loc D.nbr i w hw) ↥C.LL.1 g := by sorry
