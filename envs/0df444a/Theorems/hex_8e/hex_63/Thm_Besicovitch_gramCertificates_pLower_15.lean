-- Prove2me | Theorems.hex_8e.hex_63.Thm_Besicovitch_gramCertificates_pLower_15
-- name    : Besicovitch.gramCertificates_pLower_15
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:01.231195+00:00
-- url     : https://prove2.me/theorems/8e638b9f-2609-5a95-ad04-a97e667bed5f
-- title:
--   Besicovitch: gram Certificates p Lower 15
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L484-L485
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L484-L485

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_15 :
    (gramCertificates 15).pLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_15
