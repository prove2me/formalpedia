-- Prove2me | Theorems.hex_d9.hex_64.Thm_Formalism_IndefR_principalLevelFrame_LN_le_Minf
-- name    : Formalism.IndefR.principalLevelFrame.LN_le_Minf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:35:34.664849+00:00
-- url     : https://prove2.me/theorems/d9647d8e-5c7e-548a-ad0c-e31fd506404f
-- title:
--   principal Level Frame: LN le Minf
-- statement:
--   The principal Level Frame construction uses the LN le Minf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CompZeroOfOrth.lean#L91-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CompZeroOfOrth.lean#L91-L91

import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_42.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_FixNLeMulRight
import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostD'
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ} {Sp : D.what₂.Tau → SPar}
variable {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
variable {P : RowPsi V n} {M : Mult.DSModel V Sp}

theorem Formalism.IndefR.principalLevelFrame.LN_le_Minf (N : ℕ) : LN θ P M N ≤ Minf θ P M := by sorry
