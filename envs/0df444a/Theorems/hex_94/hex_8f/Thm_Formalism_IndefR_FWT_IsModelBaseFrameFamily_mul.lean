-- Prove2me | Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
-- name    : Formalism.IndefR.FWT.IsModelBaseFrameFamily.mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:44:05.947997+00:00
-- url     : https://prove2.me/theorems/948fc107-17af-55af-bec8-212670542ac9
-- title:
--   Is Model Base Frame Family: mul
-- statement:
--   The Is Model Base Frame Family construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L232-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsChosenExtremalVector.lean#L232-L238

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul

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
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7} {r : ℕ} {Comp : Type} {X : Comp → Data D.host.E r}

theorem Formalism.IndefR.FWT.IsModelBaseFrameFamily.mul {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {hr : V.rank = r}
    {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ} (h : IsModelBaseFrameFamily M hr x₀) (ρ : D.what₂.Tau)
    (g : Matrix (Fin V.rank) (Fin V.rank) ℂ) :
    Matrix.reindex (finCongr hr) (finCongr hr) g * x₀ (tauE D ρ) =
      Matrix.reindex (finCongr hr) (finCongr hr) (g * x0Mat M ρ) := by sorry
