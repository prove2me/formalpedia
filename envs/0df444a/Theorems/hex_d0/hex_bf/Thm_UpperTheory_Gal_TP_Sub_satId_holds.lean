-- Prove2me | Theorems.hex_d0.hex_bf.Thm_UpperTheory_Gal_TP_Sub_satId_holds
-- name    : UpperTheory.Gal.TP.Sub.satId_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:59:53.188483+00:00
-- url     : https://prove2.me/theorems/d0bf40fa-9f53-5c9d-b356-be6f28e7389f
-- title:
--   Sub: sat Id holds
-- statement:
--   The Sub construction uses the sat Id holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SplitLineSubtraction/PSatId.lean#L23-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SplitLineSubtraction/PSatId.lean#L23-L58

import Mathlib
import Definitions.hex_95.hex_38.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_TwoUpOKOf
import Definitions.hex_78.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SplitLineSubtraction_PSatId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Host Formalism.ConjugateSelfDual Formalism.BasicNotions GlobalTheory.HeckeGal GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open UpperTheory.V.Af (algSat)
open UpperTheory.Gal.TP.Sub

theorem UpperTheory.Gal.TP.Sub.satId_holds :
    SatId := by sorry
