-- Prove2me | Theorems.hex_65.hex_bb.Thm_MazurTransfer_order49_recurrence3_scaled2_block_1
-- name    : MazurTransfer.order49_recurrence3_scaled2_block_1
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-06T23:49:48.094152+00:00
-- url     : https://prove2.me/theorems/65bb83fd-f3b1-4660-b9bf-ee619e14cfc9
-- title:
--   Third order-seven recurrence: scalar2 coefficient block 1
-- statement:
--   Let $L,R$ be the exact integer coefficient lists of the two sides of the cleared scalar identity at index 2 in the third order-seven pseudo-division recurrence. Their block beginning at index $32$, of length at most32, agrees: $$\operatorname{take}_{32}(\operatorname{drop}_{32}(L))=\operatorname{take}_{32}(\operatorname{drop}_{32}(R)).$$ The16 blocks, together with the separately certified empty tails, reconstruct the entire original list equality.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c; Apache-2.0 original attribution retained in the original parent reconstruction. Published integer model definitions retain their original values, with separate standard-axiom checked comparisons. This splits the original full scalar2 kernel calculation into the original16 blocks of32 and an empty tail after512. Ordinary decide +kernel checks the exact coefficients; no native_decide, axioms, new hypotheses or proof-resource increases. Named downstream consumer: the exact original full scalar2_scaled_checked list identity and rational scalarResidual3Coefficient2.

import Definitions.hex_26.hex_f6.Def_MazurTransfer_Order49Recurrence3IntegerArithmetic

theorem MazurTransfer.order49_recurrence3_scaled2_block_1 : (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledLeft.drop 32).take 32 = (MazurTransfer.Order49Recurrence3Standalone.MazurTorsion.Kubert.OrderSevenBacktrackingCertificate.Internal.ResultantCertificate.IntegerDenseCertificate.scalar2ScaledRight.drop 32).take 32 := by sorry
