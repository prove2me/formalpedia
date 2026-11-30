-- Prove2me | Theorems.hex_77.hex_41.Thm_P2M_Formalism_IndefR_Fin_U1_exists_splitIdem__0f1ea856796e
-- name    : P2M_Formalism_IndefR_Fin_U1_exists_splitIdem__0f1ea856796e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:29:13.644816+00:00
-- url     : https://prove2.me/theorems/7741b896-6ff1-5878-b4e8-b188d52fddc1
-- title:
--   P2 M Formalism Indef R Fin U1 exists split Idem  0f1ea856796e: P2 M Formalism Indef R Fin U1 exists split Idem  0f1ea856796e
-- statement:
--   The P2 M Formalism Indef R Fin U1 exists split Idem  0f1ea856796e construction uses the P2 M Formalism Indef R Fin U1 exists split Idem  0f1ea856796e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FiniteAdeleSndAlgebraMap.lean#L67-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FiniteAdeleSndAlgebraMap.lean#L67-L202

import Definitions.hex_2c.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CircleEqOneOfRePos
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7} (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
include hΔ hδ0 hδ

theorem P2M_Formalism_IndefR_Fin_U1_exists_splitIdem__0f1ea856796e (v : HeightOneSpectrum (𝓞 D.host.F)) (s : v.adicCompletion D.host.F)
    (hs : s * s = algebraMap D.host.F (v.adicCompletion D.host.F) Δ) :
    ∃ e, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) (epv v) := by sorry

alias «Formalism».«IndefR».«Fin».«U1».«exists_splitIdem'» := P2M_Formalism_IndefR_Fin_U1_exists_splitIdem__0f1ea856796e
