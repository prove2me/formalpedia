-- Prove2me | Theorems.hex_8e.hex_42.Thm_Formalism_MainNotions_N_K_SplitLatticeDiagonal_admG5_of_adm51_admG5
-- name    : Formalism.MainNotions.N.K.SplitLatticeDiagonal.admG5_of_adm51_admG5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:47:33.542479+00:00
-- url     : https://prove2.me/theorems/8e42e877-804b-5e71-8e10-083dcf432480
-- title:
--   Split Lattice Diagonal: adm G5 of adm51 adm G5
-- statement:
--   The Split Lattice Diagonal construction uses the adm G5 of adm51 adm G5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/AdmG5OfAdm51AdmG5.lean#L45-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/AdmG5OfAdm51AdmG5.lean#L45-L86

import Mathlib
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_d8.hex_1c.Def_Formalism_AdmissibleDesigns_AdmG5OfAdm51AdmG5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.SplitLatticeDiagonal

theorem Formalism.MainNotions.N.K.SplitLatticeDiagonal.admG5_of_adm51_admG5 {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (hπ : π ∈ D.nd.Z i)
    (h51 : LargeLevelLemmas.adm51 i r ρ π) (h5 : EmbeddingTypes.admG5 i r ρ π) : TruncatedSeriesCountingIdentities.admG5 i r := by sorry
