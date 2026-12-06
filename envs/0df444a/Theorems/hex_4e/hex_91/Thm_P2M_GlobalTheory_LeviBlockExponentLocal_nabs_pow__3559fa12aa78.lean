-- Prove2me | Theorems.hex_4e.hex_91.Thm_P2M_GlobalTheory_LeviBlockExponentLocal_nabs_pow__3559fa12aa78
-- name    : P2M_GlobalTheory_LeviBlockExponentLocal_nabs_pow__3559fa12aa78
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:44.205387+00:00
-- url     : https://prove2.me/theorems/4e913be2-1e41-5985-bfcd-fc3601950db4
-- title:
--   P2 M Global Theory Levi Block Exponent Local nabs pow  3559fa12aa78: P2 M Global Theory Levi Block Exponent Local nabs pow  3559fa12aa78
-- statement:
--   The P2 M Global Theory Levi Block Exponent Local nabs pow  3559fa12aa78 construction uses the P2 M Global Theory Levi Block Exponent Local nabs pow  3559fa12aa78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L17-L20

import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.LeviBlockExponentLocal GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_LeviBlockExponentLocal_nabs_pow__3559fa12aa78 (u : kˣ) (n : ℕ) : nabs k (u ^ n) = nabs k u ^ n := by sorry

alias «GlobalTheory».«LeviBlockExponentLocal».«nabs_pow'» := P2M_GlobalTheory_LeviBlockExponentLocal_nabs_pow__3559fa12aa78
