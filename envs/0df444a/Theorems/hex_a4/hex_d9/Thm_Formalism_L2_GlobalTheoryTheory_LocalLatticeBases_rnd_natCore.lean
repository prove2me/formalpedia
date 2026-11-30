-- Prove2me | Theorems.hex_a4.hex_d9.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_natCore
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_natCore
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:16.342255+00:00
-- url     : https://prove2.me/theorems/a4d9714e-b3be-5417-a57a-27b82ed918c0
-- title:
--   Local Lattice Bases: rnd nat Core
-- statement:
--   The Local Lattice Bases construction uses the rnd nat Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L196-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PRUpLoc.lean#L196-L220

import Definitions.hex_a6.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RndLinkAdmTOf
import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 4000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_natCore (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT)
    {g : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) → Fr D i hi → ℂ} (hg : g ∈ AdFun (Tf.cls i hi).lev (embT D))
    (yc yu yd η η' : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (γ γ' : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi)) (κ κ' : (Tf.cls i hi).lev.U)
    (hsup : ∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η.1 = 1)
    (hsup' : ∀ v', v' ≠ (Tf.atT.eV v).1 → bc (prV (E := D.host.E) v') η'.1 = 1)
    (hU : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ.1 * yu.1 = yc.1 * η.1 * κ.1)
    (hD : bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ'.1 * yd.1 = yu.1 * η'.1 * κ'.1)
    (hk : η.1 * κ.1 * η'.1 * κ'.1 ∈ (Tf.cls i hi).lev.U) :
    natTr Tf i hi γ κ (natTr Tf i hi γ' κ' (fun s => g yd ((Tf.val i hi).eY s))) = fun s => g yc ((Tf.val i hi).eY s) := by sorry
