-- Prove2me | Theorems.hex_bc.hex_ca.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_fac_embDomain
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.Gen.fac_embDomain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:25.685555+00:00
-- url     : https://prove2.me/theorems/bcca3bff-ef1a-5957-af16-1f1fde63eccc
-- title:
--   Gen: fac emb Domain
-- statement:
--   The Gen construction uses the fac emb Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FacEmbDomain.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FacEmbDomain.lean#L11-L15

import Definitions.hex_6c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnGePProdRat
import Definitions.hex_7f.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FacEmbDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.MainNotions.FormalGroupSystem.Pf.Gen

theorem Formalism.MainNotions.FormalGroupSystem.Pf.Gen.fac_embDomain {σ τ : Type} (e : σ ↪ τ) (κ : σ →₀ ℕ) : fac (Finsupp.embDomain e κ) = fac κ := by sorry
