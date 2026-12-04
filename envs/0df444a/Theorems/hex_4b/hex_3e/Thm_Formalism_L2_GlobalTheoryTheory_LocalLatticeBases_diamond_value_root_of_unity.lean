-- Prove2me | Theorems.hex_4b.hex_3e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_value_root_of_unity
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diamond_value_root_of_unity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:59:49.33908+00:00
-- url     : https://prove2.me/theorems/4b3e8ca1-030b-5985-aea0-6d41a3d192a6
-- title:
--   Local Lattice Bases: diamond value root of unity
-- statement:
--   The Local Lattice Bases construction uses the diamond value root of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L71-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L71-L99

import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.diamond_value_root_of_unity (Tf : FormsTied D u) (hC : ChiFin Tf) (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ)
    (c : (D.mem u).C.cls 0) :
    ∃ (γ : GL (Fin (D.R.N 0)) D.host.E) (hγ : γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
      (r : D.what₂.LL), (∃ n : ℕ, 0 < n ∧ D.what₂.embLL r ^ n = 1) ∧
      ∀ (x : ((D.fm u).lat 0).V) z, (D.fm u).emb 0 (t2sRv v a x) c z =
        D.what₂.embLL r * (D.fm u).emb 0 x ((D.fm u).dil 0 v a c)
          ((Tf.val 0 (Nat.zero_le _)).eY.symm
            (frameTranslate (embT D) (fun τ x => embedding_conj_compat D τ x) γ hγ ((Tf.val 0 (Nat.zero_le _)).eY z))) := by sorry
