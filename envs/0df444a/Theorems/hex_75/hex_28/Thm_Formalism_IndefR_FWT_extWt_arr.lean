-- Prove2me | Theorems.hex_75.hex_28.Thm_Formalism_IndefR_FWT_extWt_arr
-- name    : Formalism.IndefR.FWT.extWt_arr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:42:47.15316+00:00
-- url     : https://prove2.me/theorems/75282a74-7872-5e84-b116-b083249b42c5
-- title:
--   FWT: ext Wt arr
-- statement:
--   The FWT construction uses the ext Wt arr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L121-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L121-L126

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)

theorem Formalism.IndefR.FWT.extWt_arr (τ : D.what₂.Tau) {p : ℕ} (hp : p ≤ V.rank) (h : ∀ a, M.ε τ a = decide ((a : ℕ) < p)) (c a : Fin V.rank)
    (ha : (a : ℕ) = if (c : ℕ) < V.rank - p then p + c else c - (V.rank - p)) :
    extWt M τ (arr (nNeg (M.ε τ)) c) = Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ) a := by sorry
