-- Prove2me | Theorems.hex_75.hex_84.Thm_Formalism_IndefR_PHeisFC_cE_tmul
-- name    : Formalism.IndefR.PHeisFC.cE_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:55:57.565952+00:00
-- url     : https://prove2.me/theorems/7584f7c9-aa66-58f0-8f5d-9e51a771ceef
-- title:
--   PHeis FC: c E tmul
-- statement:
--   The PHeis FC construction uses the c E tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PHeisFC.lean#L31-L34

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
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
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem Formalism.IndefR.PHeisFC.cE_tmul (e : E) (k : Fin (Module.finrank F E)) :
    cE F E ((1 : AF F) ⊗ₜ[F] e) k = algebraMap F (AF F) ((Module.finBasis F E).repr e k) := by sorry
